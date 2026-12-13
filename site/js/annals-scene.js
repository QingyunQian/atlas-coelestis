// Each pin is one entry. Only the horizontal coordinate encodes a date.
window.AnnalsScene = (() => {
  const tools = [
    ['almanac','星河年鉴 · 理论谱系','Almanac · Theory families'],
    ['scholars','群贤星座','Scholars'],
    ['clocks','项目历史','Project history']
  ];

  // Publication metadata matches catalog/refs/46_QuantumInformation.bib and
  // catalog/refs/05_DFT.bib. The prompts use modern notation for teaching.
  const history = [
    {
      title:['从局域模型到量子关联','From local models to quantum correlations'],
      stops:[
        {
          id:'QI-04',year:1969,doi:'10.1103/physrevlett.23.880',
          paper:'Proposed Experiment to Test Local Hidden-Variable Theories',
          title:['局域模型的界','The local bound'],
          context:['1969 年，Clauser、Horne、Shimony 和 Holt 提出了一种检验局域隐变量理论的实验方案。',
            'In 1969, Clauser, Horne, Shimony and Holt proposed an experiment to test local hidden-variable theories.'],
          question:['用现代 CHSH 的记法，双方各有两种设置，结果均为 ±1。令 Eₓᵧ 为设置 x、y 下结果乘积的平均值。局域模型对 |S| = |E₀₀ + E₀₁ + E₁₀ − E₁₁| 给出怎样的上界？',
            'In modern CHSH notation, each party has two settings and outcomes ±1. Let Eₓᵧ be the mean of the product at settings x and y. How large can |S| = |E₀₀ + E₀₁ + E₁₀ − E₁₁| be in a local model?'],
          hint:['先取一组局域确定性结果 a₀、a₁、b₀、b₁。把和式按 a₀ 和 a₁ 分组。',
            'Start with a deterministic local assignment a₀, a₁, b₀, b₁. Group the terms by a₀ and a₁.'],
          answer:['确定性情形下，S = a₀(b₀ + b₁) + a₁(b₀ − b₁)。b₀、b₁ 都取 ±1，故两个括号中恰有一个为 0，另一个为 ±2。局域模型是这些赋值的凸组合，取平均仍有 −2 ≤ S ≤ 2。四个结果都取 +1 即可达到 S = 2。',
            'For a deterministic assignment, S = a₀(b₀ + b₁) + a₁(b₀ − b₁). Since b₀ and b₁ are ±1, one bracket is zero and the other is ±2. Local models are convex mixtures of these assignments, so averaging preserves −2 ≤ S ≤ 2. Setting all four outcomes to +1 gives S = 2.']
        },
        {
          id:'QI-11',year:1980,doi:'10.1007/bf00417500',
          paper:"Quantum generalizations of Bell's inequality",
          title:['量子模型的界','The quantum bound'],
          context:['1980 年，Tsirelson（论文署名 Cirel’son）研究了量子关联仍须满足的 Bell 型不等式。',
            'In 1980, Tsirelson (listed as Cirel’son on the paper) studied Bell-type inequalities that quantum correlations still obey.'],
          question:['在有限维双体系统中，令 A₀、A₁ 与 B₀、B₁ 分别为两方的 ±1 厄米可观测量。CHSH 量 S 的绝对值最大可达多少？',
            'In a finite-dimensional bipartite system, let A₀, A₁ and B₀, B₁ be the parties’ respective Hermitian observables with outcomes ±1. What is the largest possible absolute CHSH value?'],
          hint:['把相关系数写成 Aₓ ⊗ Bᵧ 的期望值。平方 CHSH 算符时，用到每个可观测量的平方为单位算符。',
            'Write each correlator as the expectation of Aₓ ⊗ Bᵧ. Square the CHSH operator using the fact that each observable squares to the identity.'],
          answer:['CHSH 算符 C = A₀ ⊗ (B₀ + B₁) + A₁ ⊗ (B₀ − B₁) 满足 C² = 4I − [A₀,A₁] ⊗ [B₀,B₁]。每个对易子的算符范数至多为 2，因此 ‖C‖² ≤ 8，给出 |S| ≤ 2√2。对态 (|00⟩ + |11⟩)/√2，取 A₀ = Z、A₁ = X，以及 B₀ = (Z + X)/√2、B₁ = (Z − X)/√2，其中 X、Z 是泡利矩阵，此时 E₀₀、E₀₁、E₁₀ 为 1/√2，E₁₁ 为 −1/√2，故上界可以达到。',
            'The CHSH operator C = A₀ ⊗ (B₀ + B₁) + A₁ ⊗ (B₀ − B₁) obeys C² = 4I − [A₀,A₁] ⊗ [B₀,B₁]. Each commutator has operator norm at most 2, so ‖C‖² ≤ 8 and |S| ≤ 2√2. On (|00⟩ + |11⟩)/√2, take A₀ = Z, A₁ = X, B₀ = (Z + X)/√2 and B₁ = (Z − X)/√2 for Pauli matrices X and Z. Then E₀₀, E₀₁ and E₁₀ are 1/√2 and E₁₁ is −1/√2, so the bound is attained.']
        }
      ]
    },
    {
      title:['从基态密度到自洽方程','From ground-state density to self-consistency'],
      stops:[
        {
          id:'DF-02',year:1964,doi:'10.1103/physrev.136.b864',
          paper:'Inhomogeneous Electron Gas',
          title:['以密度为变量','Density as a variable'],
          context:['1964 年，Hohenberg 和 Kohn 用电子密度表述了外势中相互作用电子的基态变分原理。',
            'In 1964, Hohenberg and Kohn formulated a ground-state variational principle for interacting electrons in an external potential using the electron density.'],
          question:['固定粒子数、动能算符和电子间相互作用。若比较两个不同的外势，对同一个允许的试探密度，能量泛函中的哪一项会随外势改变？',
            'Fix the particle number, kinetic operator and electron–electron interaction. For the same admissible trial density, which term in the energy functional changes when you change the external potential?'],
          hint:['对同一个密度 n，比较外势能的期望值 ∫ v(r)n(r) dr。',
            'Compare the external potential energy ∫ v(r)n(r) dr for the same density n.'],
          answer:['写成 Eᵥ[n] = F[n] + ∫ v(r)n(r) dr。在固定动能与相互作用的条件下，通用泛函 F[n] 与外势 v 无关。改变 v 只会改变式中的外势能项，但最小化后的基态密度与能量都可能改变。',
            'Write Eᵥ[n] = F[n] + ∫ v(r)n(r) dr. With the kinetic operator and interaction fixed, the universal functional F[n] is independent of v. Changing v changes only the external potential term at a fixed density, though it may change the minimizing density and energy.']
        },
        {
          id:'DF-03',year:1965,doi:'10.1103/physrev.140.a1133',
          paper:'Self-Consistent Equations Including Exchange and Correlation Effects',
          title:['引入辅助轨道','Introducing auxiliary orbitals'],
          context:['1965 年，Kohn 和 Sham 基于这一密度泛函框架，导出了含交换与关联效应的自洽方程。',
            'In 1965, Kohn and Sham used this density-functional framework to develop self-consistent equations with exchange and correlation effects.'],
          question:['在现代 Kohn–Sham 表述中，辅助体系的电子彼此不相互作用。若它能重现相互作用体系的基态密度，能量泛函如何补回辅助轨道未描述的贡献？',
            'In the modern Kohn–Sham formulation, the auxiliary electrons do not interact. If that system can reproduce the interacting ground-state density, how does the energy functional account for contributions missing from the auxiliary orbitals?'],
          hint:['从通用泛函 F[n] 中减去非相互作用动能和经典 Hartree 能。剩下的是什么？',
            'Subtract the noninteracting kinetic energy and the classical Hartree energy from F[n]. What remains?'],
          answer:['将 F[n] 分解为非相互作用动能、Hartree 能与交换关联能之和。辅助轨道给出非相互作用动能，Hartree 项给出经典库仑能，交换关联项收纳其余贡献，包括相互作用与非相互作用动能之间的差。在适用的自洽方程中，Hartree 势和交换关联势与外势相加，所得轨道密度又用于更新这些势。实践中通常采用近似的交换关联泛函。',
            'Write F[n] as Tₛ[n] plus the Hartree energy plus the exchange–correlation energy. The auxiliary orbitals give the noninteracting kinetic energy Tₛ. The Hartree term gives the classical Coulomb energy. The exchange–correlation term accounts for the rest, including the difference between interacting and noninteracting kinetic energies. Where the self-consistent equations apply, the Hartree and exchange–correlation potentials are added to the external potential, and the resulting orbital density updates those potentials. In practice, the exchange–correlation functional is usually approximated.']
        }
      ]
    }
  ];

  function historicalPaths(api, star, tr){
    const paths=history.filter(path=>path.stops.every(stop=>api.byId.has(stop.id)));
    if(!paths.length)return null;
    const section=document.createElement('section');
    section.className='annals-history';
    section.setAttribute('aria-labelledby','annals-history-title');
    const translate=pair=>Atlas.escape(tr(...pair));
    section.innerHTML=`<h3 id="annals-history-title" tabindex="-1">${tr('历史学习路径','Historical learning paths')}</h3>
      <div class="annals-paths" role="group" aria-label="${tr('选择学习路径','Choose a learning path')}">
        ${paths.map(({title},i)=>`<button type="button" aria-controls="annals-path-${i}">${translate(title)}</button>`).join('')}
      </div>
      ${paths.map(({stops},i)=>`<div class="annals-path" id="annals-path-${i}" hidden>
        <div class="annals-stops" role="group" aria-label="${tr('文献顺序','Publication sequence')}">
          ${stops.map(stop=>`<button type="button" aria-controls="annals-stop-${stop.id}">
            <time datetime="${stop.year}">${stop.year}</time> ${translate(stop.title)}</button>`).join('')}
        </div>
        ${stops.map(stop=>`<article class="annals-stop" id="annals-stop-${stop.id}" hidden>
          <p>${translate(stop.context)}</p>
          <h4>${translate(stop.question)}</h4>
          <details><summary>${tr('查看提示','Show hint')}</summary><p>${translate(stop.hint)}</p></details>
          <details><summary>${tr('查看完整解答','Show full answer')}</summary><p>${translate(stop.answer)}</p></details>
          <div class="annals-reading">
            <a href="https://doi.org/${stop.doi}" target="_blank" rel="noopener" lang="en">${Atlas.escape(stop.paper)} ↗</a>
            <button type="button" data-theory="${stop.id}">${tr('打开目录条目','Open catalogue entry')} · ${stop.id} ↗</button>
          </div>
        </article>`).join('')}
      </div>`).join('')}`;

    const pathButtons=[...section.querySelectorAll('.annals-paths button')];
    const pathPanels=[...section.querySelectorAll('.annals-path')];
    function choosePath(index){
      pathButtons.forEach((button,i)=>button.setAttribute('aria-pressed',String(i===index)));
      pathPanels.forEach((panel,i)=>{panel.hidden=i!==index;});
    }
    pathButtons.forEach((button,i)=>{button.onclick=()=>choosePath(i);});
    pathPanels.forEach((panel,i)=>{
      const buttons=[...panel.querySelectorAll('.annals-stops button')];
      const articles=[...panel.querySelectorAll('article')];
      function chooseStop(index){
        buttons.forEach((button,j)=>button.setAttribute('aria-current',j===index?'step':'false'));
        articles.forEach((article,j)=>{article.hidden=j!==index;});
      }
      buttons.forEach((button,j)=>{button.onclick=()=>chooseStop(j);});
      chooseStop(Math.max(0,paths[i].stops.findIndex(stop=>stop.id===star?.id)));
    });
    for(const button of section.querySelectorAll('[data-theory]')){
      button.onclick=()=>api.select(api.byId.get(button.dataset.theory));
    }
    choosePath(Math.max(0,paths.findIndex(path=>path.stops.some(stop=>stop.id===star?.id))));
    return section;
  }

  function render(root,{api,star,open,select,tr}) {
    const groups=new Map();
    for(const t of api.stars){
      const year=t.referenceYear || null;
      if(!groups.has(year))groups.set(year,[]);
      groups.get(year).push(t);
    }
    const years=[...groups.keys()].filter(Boolean).sort((a,b)=>a-b);
    const first=years[0],last=years.at(-1);
    if(groups.has(null))years.push(null);
    const undated=tr('未纪年','Undated');
    let focus=star || groups.get(first || null)[0];
    const paths=historicalPaths(api,star,tr);
    const scene=document.createElement('section');
    scene.className='annals-scene';
    scene.innerHTML=`
      <div class="annals-key">
        <div>${tr('每颗星代表一条理论，横坐标为所引文献的最早出版年。此年份不能判定首创时间。',
          'Each star marks one theory by its earliest cited publication. Dates do not establish priority.')}
          ${paths?`<button type="button" class="annals-history-link">${tr('探索历史问题','Explore historical questions')} ↓</button>`:''}</div>
        <button type="button" class="annals-pause">${tr('Ⅱ 暂停流光','Ⅱ Pause flow')}</button>
      </div>
      <svg class="annals-water" aria-hidden="true"></svg>
      <div class="annals-picker">
        <button type="button" aria-label="${tr('上一个年份','Previous year')}">←</button>
        <select aria-label="${tr('文献年份','Publication year')}"></select>
        <button type="button" aria-label="${tr('下一个年份','Next year')}">→</button>
        <select aria-label="${tr('此年条目','Entries for this year')}"></select>
      </div>
      <div class="annals-playback">
        <button type="button" data-annals="sands">${tr('▷ 按年播放','▷ Play by year')}</button>
        <small>${tr('上图按年份跨度排列，播放时每个有文献的年份等长。','The chart uses elapsed years. Playback gives each cited year equal time.')}</small>
      </div>
      <div class="annals-source" aria-live="polite" aria-atomic="true">
        <button type="button"></button>
        <p></p>
      </div>
      <div class="annals-tools">${tools.map(([key,zh,en])=>
        `<button type="button" data-annals="${key}">${tr(zh,en)} ↗</button>`).join('')}</div>`;
    root.append(scene);
    if(paths){
      scene.append(paths);
      scene.querySelector('.annals-history-link').onclick=()=>paths.querySelector('h3').focus();
    }
    const river=scene.querySelector('svg');
    const [yearMenu,entryMenu]=scene.querySelectorAll('select');
    const pause=scene.querySelector('.annals-pause'),title=scene.querySelector('.annals-source button');
    const [back,next]=scene.querySelectorAll('.annals-picker button');
    const citation=scene.querySelector('.annals-source p');
    years.forEach(y=>yearMenu.add(new Option(y || undated)));
    pause.onclick=()=>{
      const paused=scene.classList.toggle('annals-paused');
      pause.textContent=paused?tr('▷ 继续流光','▷ Resume flow'):tr('Ⅱ 暂停流光','Ⅱ Pause flow');
    };
    for(const btn of scene.querySelectorAll('[data-annals]')){
      btn.onclick=()=>open(btn.dataset.annals,focus);
    }
    title.onclick=()=>select(focus);
    const chooseYear=i=>show(groups.get(years[i])[0]);
    back.onclick=()=>chooseYear(yearMenu.selectedIndex-1);
    next.onclick=()=>chooseYear(yearMenu.selectedIndex+1);
    yearMenu.onchange=()=>chooseYear(yearMenu.selectedIndex);
    entryMenu.onchange=()=>show(api.byId.get(entryMenu.value));

    const pins=new Map();
    function show(t){
      focus=t;
      const year=t.referenceYear || null;
      const index=years.indexOf(year);
      yearMenu.selectedIndex=index;
      back.disabled=index===0;
      next.disabled=index===years.length-1;
      const entries=groups.get(year);
      entryMenu.replaceChildren(...entries.map((s,i)=>new Option(`${i+1}/${entries.length} · ${s.id} · ${s.name}`,s.id)));
      entryMenu.value=t.id;
      title.textContent=t.name+'  ↗';
      title.setAttribute('aria-label',tr('选中理论 ','Select theory ')+t.id+' · '+t.name);
      citation.textContent=t.ref || tr('暂无可核对的文献记录。','No citation is recorded.');
      mark();
    }

    function mark(){
      const marker=river.querySelector('.annals-mark');
      if(!marker)return;
      const pin=pins.get(focus);
      if(!pin){marker.replaceChildren();return;}
      const {x,y}=pin;
      const label=Math.max(46,Math.min(river.clientWidth-46,x));
      marker.innerHTML=`<path d="M${label} 53 L${x} ${y-19} M${x} ${y+19} V254" stroke-dasharray="2 4"/>
        <text x="${label}" y="30">${focus.referenceYear}</text>
        <text x="${label}" y="47">${Atlas.escape(focus.id)}</text>
        <g transform="translate(${x} ${y})">
          <circle r="18" stroke-dasharray="1 3"/><circle r="13"/>
          <path fill="#ffe9af" d="M0-19L3-3 14 0 3 3 0 19-3 3-14 0-3-3Z"/>
        </g>`;
    }

    function draw(){
      const width=river.clientWidth;
      if(!width || !first)return;
      const span=width-60;
      const rank=y=>(y-first)/(last-first || 1);
      const position=u=>30+span*u;
      const mid=u=>150+34*Math.sin(7.8*u-1)+13*Math.sin(13*u+.5);
      river.setAttribute('viewBox',`0 0 ${width} 282`);
      let lines='';
      for(let lane=-16;lane<=16;lane++){
        const points=[];
        for(let step=-15;step<=95;step++){
          const u=step/80;
          const y=mid(u)+lane*(2.5+1.25*Math.sin(13*u+.08*lane))+7*Math.cos(17*u+lane*.32);
          points.push(position(u).toFixed(1)+' '+y.toFixed(1));
        }
        const d='M'+points.join('L');
        lines+=`<path d="${d}" stroke="${lane%5?'#ada8f2':'#f7cb92'}"/>`;
        if(lane%7===0)lines+=`<path class="annals-ray" d="${d}" style="animation-delay:${lane*.7}s"/>`;
      }
      let axis=`<path d="M30 254H${width-30}"/>`,dots='';
      for(let year=first;year<=last;year++){
        const x=position(rank(year));
        const edge=year===first || year===last;
        if(edge || !(year%5))axis+=`<path d="M${x} 254v-${edge||year%50===0?10:4}"/>`;
        if(edge || (!(year%(width>650?50:100)) && x>82 && x<width-82))
          axis+=`<text x="${x}" y="275">${year}</text>`;
        const entries=groups.get(year);
        if(!entries)continue;
        const u=rank(year);
        entries.forEach((t,i)=>{
          const y=mid(u)+((i+.5)/entries.length-.5)*82+6*Math.sin(year*2.7);
          pins.set(t,{x,y});
          dots+=`<circle cx="${x}" cy="${y}" r="${width<600?1.35:2}"><title>${year} · ${t.id} · ${Atlas.escape(t.name)}</title></circle>`;
        });
      }
      river.innerHTML=`<g class="annals-currents">${lines}</g><g class="annals-axis">${axis}</g>
        <g fill="#ffdda5">${dots}</g><g class="annals-mark"></g>`;
      mark();
    }
    // The two native menus offer the same selection at every screen size.
    river.onclick=e=>{
      const box=river.getBoundingClientRect();
      let best=Infinity,hit;
      for(const [t,pin] of pins){
        const distance=Math.hypot(pin.x-(e.clientX-box.left),pin.y-(e.clientY-box.top));
        if(distance<best){best=distance;hit=t;}
      }
      if(hit)show(hit);
    };
    if(!first)river.hidden=true;
    draw();
    show(focus);
    const observer=new ResizeObserver(draw);
    observer.observe(river);
    return ()=>observer.disconnect();
  }
  return {render};
})();
